"""Build the dependency-free Kraken Proof VSIX and print its path."""

import json
from pathlib import Path
from xml.sax.saxutils import escape, quoteattr
from zipfile import ZIP_DEFLATED, ZipFile


def main():
    extension = Path(__file__).resolve().parent
    repo = extension.parents[1]
    manifest = json.loads((extension / "package.json").read_text(encoding="utf-8"))
    name = manifest["name"]
    version = manifest["version"]
    publisher = quoteattr(manifest["publisher"])
    engine = quoteattr(manifest["engines"]["vscode"])
    display_name = escape(manifest["displayName"])
    description = escape(manifest["description"])
    categories = escape(",".join(manifest["categories"]))

    vsix_manifest = f'''<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011">
  <Metadata>
    <Identity Language="en-US" Id={quoteattr(name)} Version={quoteattr(version)} Publisher={publisher} />
    <DisplayName>{display_name}</DisplayName>
    <Description>{description}</Description>
    <Categories>{categories}</Categories>
    <Properties>
      <Property Id="Microsoft.VisualStudio.Code.Engine" Value={engine} />
      <Property Id="Microsoft.VisualStudio.Code.ExecutesCode" Value="true" />
    </Properties>
  </Metadata>
  <Installation><InstallationTarget Id="Microsoft.VisualStudio.Code" /></Installation>
  <Dependencies />
  <Assets>
    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true" />
    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true" />
  </Assets>
</PackageManifest>
'''
    content_types = '''<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">
  <Default Extension=".js" ContentType="text/javascript" />
  <Default Extension=".json" ContentType="application/json" />
  <Default Extension=".md" ContentType="text/markdown" />
  <Default Extension=".vsixmanifest" ContentType="text/xml" />
</Types>
'''
    archive_path = repo / "target" / "vscode" / f"{name}-{version}.vsix"
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    entry_point = Path(manifest["main"])
    with ZipFile(archive_path, "w", compression=ZIP_DEFLATED) as archive:
        archive.writestr("extension.vsixmanifest", vsix_manifest)
        archive.writestr("[Content_Types].xml", content_types)
        archive.write(extension / "package.json", "extension/package.json")
        archive.write(extension / entry_point, f"extension/{entry_point.as_posix()}")
        archive.write(repo / "README.md", "extension/README.md")
    print(archive_path)


if __name__ == "__main__":
    main()
